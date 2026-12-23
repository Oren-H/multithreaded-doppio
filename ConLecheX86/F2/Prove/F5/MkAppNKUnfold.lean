import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.UnfoldDef (AppNA)
open ConLecheX86.Compose.Bridge (withArea meets_area)

namespace ConLecheX86.F2.Prove.F5.MkAppNK
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.MkAppNK

open ConLecheX86.F2.Prove.F5.MkAppN (Args mkAppNC cellAt)

local notation:70 a " ↦w* " l => ConLecheX86.Prove.Store.pointsToWords32 a l

/-! ## The model: `mkAppNW` is `Red.mkAppN`'s run -/

/-- **The model bridge** (list form): a run of M3a's `mkAppNW` is `Red.mkAppN`'s, the state's other tables as
they were. -/
theorem mkAppN_of_W : ∀ (as : List Handle) {f h : Handle} {σ : RState} {st' : Store},
    mkAppNWF2 σ.store f as = some (h, st') → Red.mkAppNF2 f as σ = .ok (h, { σ with store := st' })
  | [], f, h, σ, st', hw => by
    simp only [mkAppNWF2, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rfl
  | a :: as, f, h, σ, st', hw => by
    simp only [mkAppNWF2] at hw
    split at hw
    · cases hw
    · rename_i fa st1 hmk
      rw [Red.mkAppNF2]
      refine ConLecheX86.Link.RM.bindA_ok.2 ⟨fa, { σ with store := st1 }, ?_, ?_⟩
      · show Red.runW (fun st => st.internEC2 (.app f a)) σ = _
        exact ConLecheX86.Link.Red.runW_ok.2 ⟨st1, hmk, rfl⟩
      · exact mkAppN_of_W as (σ := { σ with store := st1 }) hw

/-- Handles below `2^32` read back from their u32 cells. -/
theorem map_ofNat_toNat {as : List Handle} (h : ∀ a ∈ as, a < 2 ^ 32) :
    (as.map (BitVec.ofNat 32)).map BitVec.toNat = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.cons.injEq, BitVec.toNat_ofNat]
    exact ⟨Nat.mod_eq_of_lt (h a (by simp)), ih (fun b hb => h b (by simp [hb]))⟩

section Knot

variable [XHost]

def argsU (V : ConLecheX86.F2.Prove.F7.KView) (y : ConLecheX86.F2.Prove.F7.KArgs V AppNA) : Args V.T :=
  ⟨y.σ.store, y.x.img, y.x.tv, y.a.args.map (BitVec.ofNat 32)⟩

/-- What the native does not touch: the environment's cells, the H area, the kept tables, the knot's words. -/
def frameU (V : ConLecheX86.F2.Prove.F7.KView) (y : ConLecheX86.F2.Prove.F7.KArgs V AppNA) : SepProp :=
  V.envCells y.S y.B y.x.env ∗ ((y.S + 8192#64) ↦w* y.x.hs) ∗ V.keptCells y.S y.B y.x.kept ∗
    KnotWords y.S y.lim y.φ y.e

omit [XHost] in
theorem cellAt_eq0 {t : MachineData} {buf : BitVec 64} (hsi : t.regs.rsi.toBitVec = buf)
    (hdx : t.regs.rdx.toBitVec.toNat = 0) : t.regs.rsi.toBitVec + t.regs.rdx.toBitVec * 4#64 = buf := by
  rw [cellAt_eq hsi hdx]
  simp

/-- The knot's memory is the native's plus the frame. -/
theorem preU_eq (V : ConLecheX86.F2.Prove.F7.KView) (nd dg : Nat) (y : ConLecheX86.F2.Prove.F7.KArgs V AppNA) (t : MachineData)
    (h14 : t.regs.r14.toBitVec = y.S) (h15 : t.regs.r15.toBitVec = y.B) (hsi : t.regs.rsi.toBitVec = y.a.buf)
    (hdx : t.regs.rdx.toBitVec.toNat = 0) :
    (ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK V nd).pre y t = ((natC V dg).pre (argsU V y, y.lo) t ∗ frameU V y) := by
  simp only [ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK, ConLecheX86.F2.Prove.F7.rmC, natC, withArea, lendC, ownC, qC, argsU, frameU, ConLecheX86.F2.Prove.F7.KCells, AppNA.xcells,
    cellAt, cellAt_eq0 hsi hdx, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

omit [XHost] in
/-- The knot's memory at the return from the native's and the frame. -/
theorem postU_eq (V : ConLecheX86.F2.Prove.F7.KView) (y : ConLecheX86.F2.Prove.F7.KArgs V AppNA) (t : MachineData) (img' : StoreImg2)
    (h14 : t.regs.r14.toBitVec = y.S) (h15 : t.regs.r15.toBitVec = y.B) (hsi : t.regs.rsi.toBitVec = y.a.buf)
    (hdx : t.regs.rdx.toBitVec.toNat = 0) :
    (((cellAt t ↦w* y.a.args.map (BitVec.ofNat 32)) ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        V.T.cells t.regs.r14.toBitVec y.x.tv)) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
      frameU V y =
    (ConLecheX86.F2.Prove.F7.KCells V y.S y.B (imgOf V y.x img') ∗ KnotWords y.S y.lim y.φ y.e ∗ AppNA.xcells y.a ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) := by
  simp only [frameU, ConLecheX86.F2.Prove.F7.KCells, imgOf, AppNA.xcells, cellAt, cellAt_eq0 hsi hdx, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

theorem mkAppNK_unfold_of_meets {V : ConLecheX86.F2.Prove.F7.KView} {nd dg : Nat} (hroom : dg + 32 ≤ nd)
    (hc : (mkAppNC V.T).Meets (dg + 32) (Kraken.Labels.label! "mk_app_n")) :
    (ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK V nd).Meets 0 (Kraken.Labels.label! "mk_app_n") := by
  refine Contract.Meets.refine (meets_area (lent_meets hc)) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hlf, hla⟩, hrep, _, _, _, hneed⟩ := hargs
  obtain ⟨hka, ⟨hxa, _⟩, harea⟩ := hacc
  have hlt : ∀ a ∈ y.a.args, a < 2 ^ 32 := fun a ha => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hla a ha)
  have hmap := map_ofNat_toNat hlt
  refine ⟨(argsU V y, y.lo), frameU V y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    rw [preU_eq V nd dg y t.noMem h14 h15 hsi hdx]
    exact entails_refl _
  ·
    refine ⟨⟨hrep.1, hrep.2.1, ?_, ?_, ?_⟩, by simp only at hneed ⊢; omega⟩
    · show (y.σ.store.decodeE t.regs.rdi.toBitVec.toNat).isSome
      rw [hdi]; exact decode_of_live hrep.1.wf hlf
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      show (y.σ.store.decodeE (BitVec.ofNat 32 a).toNat).isSome
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt a ha)]
      exact decode_of_live hrep.1.wf (hla a ha)
    · show (y.a.args.map (BitVec.ofNat 32)).length = t.regs.rcx.toBitVec.toNat - t.regs.rdx.toBitVec.toNat
      rw [List.length_map, hcx, hdx]; rfl
  ·
    refine ⟨⟨?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hka.1
    · show V.T.acc t.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hka.2.1
    · show RdOK (t.regs.rsi.toBitVec + t.regs.rdx.toBitVec * 4#64) (4 * (y.a.args.map (BitVec.ofNat 32)).length)
      rw [cellAt_eq0 hsi hdx, List.length_map]
      exact hxa
  ·
    intro s
    simp only [withArea, lendC, ownC, qC', argsU]
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun ⟨hW, hok', hT', _, hstep, hext, hlive, hvi⟩ => ?_
    subst hvi
    have hrun : Red.mkAppNF2 y.a.f y.a.args y.σ = .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' }) := by
      refine mkAppN_of_W y.a.args ?_
      rw [← hdi, ← hmap]; exact hW
    have hkrep : ConLecheX86.F2.Prove.F7.KRep V y.fe (imgOf V y.x img') { y.σ with store := st' } :=
      ⟨hok', hT', V.env_step hrep.2.2.1 hrep.1 hext hstep, V.h_step hrep.2.2.2.1 hext,
        (by first
          | exact V.kept_step hrep.2.2.2.2 hrep.1 hext hstep
          | exact V.kept_step hrep.2.2.2.2 hext hstep)⟩
    have hgeom : ConLecheX86.F2.Prove.F7.KGeom V y.x (imgOf V y.x img') :=
      ⟨⟨hstep.1.len, hstep.1.top, hstep.1.tabs⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (imgOf V y.x img') (Entails.sepExists_right y.φ ?_)))
    have hm := postU_eq V y t.noMem img' h14 h15 hsi hdx
    simp only [cellAt, sepConj_assoc] at hm
    rw [hm]
    exact pure_intro ⟨hrun, ⟨rfl, hlive⟩, hkrep, hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hstep.1.old⟩

end Knot

end ConLecheX86.F2.Prove.F5.MkAppNK
